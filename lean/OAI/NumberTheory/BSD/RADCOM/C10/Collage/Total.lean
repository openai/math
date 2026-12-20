module

public import OAI.NumberTheory.BSD.RADCOM.C10.Collage.Canvas
public import OAI.NumberTheory.BSD.RADCOM.C10.Bank.Wires
public import OAI.NumberTheory.BSD.RADCOM.C10.Slots.CollageTask
import OAI.NumberTheory.BSD.RADCOM.Cat.Tensor.Reg

/-!
# Evaluation on the canvas

The total evaluation of a term in slots C is a cut with the stack
object of all island tuples out front, i.e. the C-tensor power of the
one-slot stack. It respects lattice operations, coefficient maps,
right tensoring, and restriction to a subfamily of slots.

Via the unwrap/rewrap square for slot words, these laws remain true in
the zipped, one-object-per-slot form (the actual evaluation). This
finishes naturality of our constructed collage.
-/

public section
namespace OAI.NumberTheory.BSD.RADCOM.C10

open Sheet Ob Arr

section

variable {S : Sheet} {I J : Type} [Finite I] [Finite J]

private theorem map_box_equiv
    (s : S.Stack I) (t : S.Stack J) (e : I ≃ J)
    (g : I → S.Arr)
    {f : S.Arr} (hf : f :ₒ s.total ⟶ t.total)
    {U : I → S.Cut} {V : J → S.Cut}
    (hg : ∀ i, g i :ₒ s.part i ⟶ t.part (e i))
    (hc : ∀ i, f ⊚ s.inc i = t.inc (e i) ⊚ g i)
    (h : ∀ i, (g i).map (U i) = V (e i)) :
    f.map (s.box U) = t.box V := by
  have e' : f = s.diag (t.reindex e) g :=
    s.inc_ext hf (s.diag_on ..)
      fun i => (hc i).trans (s.diag_inc (t.reindex e) hg i).symm
  rw [e', s.map_diag_box (t.reindex e) hg, funext h, t.reindex_box]


variable [S.Tensor] [S.Rectangle]

private theorem word_split_box (s : S.Stack I)
    {C D E : Type} [Fintype C] [Fintype D] [Fintype E]
    (e : C ⊕ D ≃ E) {Y : S.Ob}
    {U : (E → I) → S.Cut} {V : (D → I) → S.Cut}
    (hv : ∀ j, V j ≤ ((s.word D).part j * Y).full)
    (h : ∀ k,
      (splitTen (fun a => s.part (k a)) e * Y.id).map (U k) =
        ((s.word C).part (fun c => k (e (.inl c)))).full * V (fun d => k (e (.inr d)))) :
    (splitTen (fun _ => s.total) e * Y.id).map
        (((s.word E).tensorRight Y).box U) =
      (s.word C).total.full * ((s.word D).tensorRight Y).box V := by
  rw [← (s.word C).box_full, ← (s.word C).tensor_box _ (fun _ => le_rfl) hv]
  refine map_box_equiv _ _ (splitPi e (fun _ => I))
    (fun k => splitTen (fun a => s.part (k a)) e * Y.id) ?_ ?_ ?_ h
  · simp [mul_assoc]
  · intro k
    simp [mul_assoc]
  · intro k
    simp only [Stack.tensorRight_inc, Stack.tensor_inc, Stack.word, Stack.tensors_inc,
      splitPi_apply, ← mul_assoc]
    rwₒ [← comp_mul_id, ← comp_mul_id]
    rw [splitTen_nat_on (f := fun a => s.inc (k a)) (h := fun a => s.inc_on (k a))]


omit [S.Rectangle] in
private theorem diag_tensorRight (s : S.Stack I)
    {Y Z : S.Ob} {f : S.Arr} (hf : f :ₒ Y ⟶ Z) :
    s.total.id * f = (s.tensorRight Y).diag (s.tensorRight Z) (fun i => (s.part i).id * f) := by
  rwₒ [Stack.tensorRight_diag, Stack.diag_id]

end

variable {s : Kit} {Ω : Samples} {g : Prog s Ω} {ι : Type} [Fintype ι]
variable {A : Islands g ι}
variable {C : Type} [Fintype C] [Nonempty C]
variable {Y Z : s.N.Ob}

namespace Collage

variable (d : Collage A)

theorem total_cast (T : Term s (g.geo.P.repeat C) Y) (h : Y = Z) :
    d.total (T.cast h) = d.total T := by cases h; rfl

@[wt]
theorem total_le (T : Term s (g.geo.P.repeat C) Y) :
    d.total T ≤ (A.stack.total.letter C Y).full :=
  ((A.stack.word C).tensorRight Y).box_le_full _

theorem total_inf (T U : Term s (g.geo.P.repeat C) Y) :
    d.total (T ⊓ U) = d.total T ⊓ d.total U := by
  simp only [total, read, Ctx.read_inf, Stack.box_inf]

end Collage

namespace Islands.Good

variable [s.AtomLaw] (h : A.Good)
include h

theorem canvas_read_le (j : C → ι) (T : Term s (g.geo.P.repeat C) Y) :
    A.canvas.read j T ≤ ((A.stack.word C).part j * Y).full :=
  (h.table_canvas j).read_le T

theorem total_extCut (C : Type) [Fintype C] [Nonempty C] {U} (hu : U ≤ Y.full) :
    A.canvas.total (Term.extCut s (g.geo.P.repeat C) Y U) =
      (Finset.univ.ten fun _ : C => A.stack.total).full * U := by
  unfold Collage.total
  change _ = (A.stack.word C).total.full * U
  rw [← Stack.box_full, ← Stack.tensorRight_box _ _ (fun _ => le_rfl) hu]
  exact congrArg _ (funext fun j => (h.table_canvas j).read_extCut hu)

theorem total_bot (C : Type) [Fintype C] [Nonempty C] (Y : s.N.Ob) :
    A.canvas.total (⊥ : Term s (g.geo.P.repeat C) Y) = ⊥ := by
  refine Eq.trans ?_ (((A.stack.word C).tensorRight Y).box_bot)
  unfold Collage.total
  exact congrArg _ (funext fun j => (h.table_canvas j).read_bot Y)

theorem total_top (C : Type) [Fintype C] [Nonempty C] (Y : s.N.Ob) :
    A.canvas.total (⊤ : Term s (g.geo.P.repeat C) Y) = (A.stack.total.letter C Y).full := by
  refine Eq.trans ?_ (((A.stack.word C).tensorRight Y).box_full)
  unfold Collage.total
  exact congrArg _ (funext fun j => (h.table_canvas j).read_top Y)

theorem total_sup (T U : Term s (g.geo.P.repeat C) Y) :
    A.canvas.total (T ⊔ U) = A.canvas.total T ⊔ A.canvas.total U := by
  unfold Collage.total
  rw [← Stack.box_sup]
  exact congrArg _ (funext fun j => (h.table_canvas j).read_sup T U)

theorem total_map (T : Term s (g.geo.P.repeat C) Y) {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) :
    A.canvas.total (T.map Z f) = (A.stack.total.withCoeff C f).map (A.canvas.total T) := by
  unfold Collage.total
  change _ = ((A.stack.word C).total.id * f).map _
  rwₒ [diag_tensorRight _ hf, Stack.map_diag_box]
  exact congrArg _ (funext fun j => (h.table_canvas j).read_map T hf)

theorem total_comap (T : Term s (g.geo.P.repeat C) Z) {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) :
    A.canvas.total (T.comap Y f) = (A.stack.total.withCoeff C f).comap (A.canvas.total T) := by
  unfold Collage.total
  change _ = ((A.stack.word C).total.id * f).comap _
  rwₒ [diag_tensorRight _ hf, Stack.comap_diag_box]
  exact congrArg _ (funext fun j => (h.table_canvas j).read_comap T hf)

theorem total_amp (T : Term s (g.geo.P.repeat C) Y) (Z : s.N.Ob) :
    A.canvas.total (T.amp Z) = A.canvas.total T * Z.full := by
  unfold Collage.total
  rw [Stack.tensorRight_mul, ← Stack.tensorRight_box _ _ (fun j => h.canvas_read_le j T) le_rfl]
  exact congrArg _ (funext fun j => (h.table_canvas j).read_amp T Z)

variable [s.PPLaw]
variable {D E : Type} [Fintype D] [Fintype E] [Nonempty E]

theorem map_total_lift_right (e : D ⊕ C ≃ E) (T : Term s (g.geo.P.repeat C) Y) :
    (A.stack.total.peel e 1 Y).map (A.canvas.total
        (T.lift (g.geo.P.repeatEmb (Function.Embedding.inr.trans e.toEmbedding)))) =
      (A.stack.total.letter D 1).full * A.canvas.total T := by
  rw [peel_one, letter_one]
  exact word_split_box _ _ (fun j => h.canvas_read_le j T) (fun k => h.map_canvas_read_lift k e T)

theorem map_total_lift (e : C ⊕ D ≃ E) (T : Term s (g.geo.P.repeat C) Y) :
    (A.stack.total.peel e Y 1).map (A.canvas.total
        (T.lift (g.geo.P.repeatEmb (Function.Embedding.inl.trans e.toEmbedding)))) =
      A.canvas.total T * (A.stack.total.letter D 1).full := by
  apply (iso_swap (A.stack.total.letter C Y) (A.stack.total.letter D 1)).mono.map_inj
      (by wt) (by wt) |>.mp
  rwₒ [← map_comp, swap_peel, swap_one_right, withCoeff_id, comp_id, map_swap_mul]
  exact h.map_total_lift_right ((Equiv.sumComm ..).trans e) T

attribute [local wt] letter_def

theorem map_total_lift_amp (e : C ⊕ D ≃ E) (T : Term s (g.geo.P.repeat C) Y) (Z : s.N.Ob) :
    (A.stack.total.peel e Y Z).map (A.canvas.total
        ((T.lift (g.geo.P.repeatEmb (Function.Embedding.inl.trans e.toEmbedding))).amp Z)) =
      A.canvas.total T * (A.stack.total.letter D Z).full := by
  have : A.stack.total.letter D Z = A.stack.total.letter D 1 * Z := by rw [← letter_mul, one_mul]
  rwₒ [h.total_amp, peel_right, map_mul_id, h.map_total_lift, mul_assoc, ← full_mul, ← this]

end Islands.Good

/-! ### Evaluation -/

@[local wt] private theorem m_def (A : Islands g ι) :
    A.M = A.stack.total * g.Cf := rfl

namespace Collage

variable (d : Collage A)

private theorem eval_unzip (T : g.Tpl C Y) :
    d.eval T = (A.stack.total.unzipLetter g.Cf C Y).comap (d.total T) :=
  rfl

theorem eval_le (T : g.Tpl C Y) : d.eval T ≤ (A.M.letter C Y).full := by
  rw [eval_unzip]
  wt

theorem map_eval (T : g.Tpl C Y) :
    (A.stack.total.unzipLetter g.Cf C Y).map (d.eval T) = d.total T :=
  (iso_unzipLetter ..).epi.map_comap (by wt)

theorem eval_castCoeff (T : g.Tpl C Y) (h : Y = Z) :
    d.eval (g.castCoeff h T) = d.eval T := by cases h; rfl

end Collage

namespace Islands.Good

attribute [local wt] letter_def Collage.eval_le

variable [s.AtomLaw] (h : A.Good)

include h in
theorem eval_image {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (T : g.Tpl C Y) :
    A.canvas.eval (g.image Z f T) = (A.M.withCoeff C f).map (A.canvas.eval T) := by
  rw [m_def]
  apply ((iso_unzipLetter A.stack.total g.Cf C Z).mono.map_inj (by wt) (by wt)).mp
  rwₒ [Collage.map_eval, Prog.image, h.total_map, ← map_comp,
    unzipLetter_withCoeff _ _ _ hf, map_comp, Collage.map_eval]

include h in
theorem eval_preimage {f : s.N.Arr} (hf : f :ₒ Y ⟶ Z) (T : g.Tpl C Z) :
    A.canvas.eval (g.preimage Y f T) = (A.M.withCoeff C f).comap (A.canvas.eval T) := by
  rwₒ [Collage.eval_unzip, Prog.preimage, h.total_comap, Collage.eval_unzip, m_def,
    ← comap_comp, ← unzipLetter_withCoeff _ _ _ hf, comap_comp]

include h in
theorem eval_amp (Z : s.N.Ob) (T : g.Tpl C Y) :
    A.canvas.eval (g.amp Z T) = A.canvas.eval T * Z.full := by
  rwₒ [Collage.eval_unzip, Prog.amp, Collage.total_cast, h.total_amp, unzipLetter_mul,
    comap_mul_id, ← Collage.eval_unzip]

include h in
theorem eval_exterior {U} (hu : U ≤ Y.full) :
    A.canvas.eval (g.exterior C Y U) = (Finset.univ.ten fun _ : C => A.M).full * U := by
  have ie := (iso_unzipTen Finset.univ (fun _ : C => A.stack.total) (fun _ => g.Cf)).epi
  apply ((iso_unzipLetter A.stack.total g.Cf C Y).mono.map_inj (by wt) (by wt)).mp
  rwₒ [Collage.map_eval, Prog.exterior, h.total_extCut, unzipLetter,
    map_mul_id, map_full, ie, tgt_unzipTen, full_mul, mul_assoc]

variable [s.PPLaw] {D E : Type} [Fintype D] [Fintype E] [Nonempty E]
include h

private theorem map_total_peel (e : C ⊕ D ≃ E) (Z : s.N.Ob) (T : g.Tpl C Y) :
    (A.stack.total.peel e (g.Cf.letter C Y) (g.Cf.letter D Z) ⊚
      A.stack.total.withCoeff E (g.Cf.peel e Y Z)).map
        (A.canvas.total (g.peel e Z T)) =
      A.canvas.total T * (A.stack.total.letter D (g.Cf.letter D Z)).full := by
  have i := iso_peel g.Cf e Y Z
  rwₒ [Prog.peel, h.total_map, ← map_comp, comp_assoc, ← withCoeff_comp,
    i.comp_inv, withCoeff_id, comp_id]
  exact h.map_total_lift_amp ..

theorem eval_peel (e : C ⊕ D ≃ E) (Z : s.N.Ob) (T : g.Tpl C Y) :
    A.canvas.eval (g.peel e Z T) =
      (A.M.peel e Y Z).comap
        (A.canvas.eval T * (A.M.letter D Z).full) := by
  have i := iso_peel A.M e Y Z
  apply (i.mono.map_inj (by wt) (by wt)).mp
  rwₒ [i.epi.map_comap]
  -- Unzip both pieces and use the peeling square.
  have l := iso_unzipLetter A.stack.total g.Cf C Y
  have r := iso_unzipLetter A.stack.total g.Cf D Z
  apply ((l.mono.mul r.mono).map_inj (by wt) (by wt)).mp
  rwₒ [← map_comp, m_def, unzipLetter_peel, ← comp_assoc, map_comp, Collage.map_eval,
    h.map_total_peel, map_mul_cut, Collage.map_eval, map_full, r.epi, tgt_unzipLetter]

theorem eval_rename (a : C ≃ E) (T : g.Tpl C Y) :
    A.canvas.eval (g.rename a T) = (A.M.rename a Y).comap (A.canvas.eval T) := by
  rw [Prog.rename_eq_peel, Collage.eval_castCoeff, h.eval_peel,
    A.M.peel_empty_right _ a (fun _ => rfl), A.M.letter_empty,
    Rectangle.full_one, mul_one, mul_one]

theorem canvas_natural : A.canvas.Natural where
  built := A.built_canvas
  weighs := h.weighs_canvas
  table := h.table_canvas
  eval_bot _ _ _ _ := by
    rw [Collage.eval_unzip, h.total_bot, comap_bot]
    exact (iso_unzipLetter ..).mono
  eval_top C _ _ Y := by
    rwₒ [Collage.eval_unzip, h.total_top, comap_full, src_unzipLetter]
    rfl
  eval_sup T U := by
    simp only [Collage.eval_unzip, h.total_sup, (iso_unzipLetter ..).epi.comap_sup]
  eval_inf T U := by simp only [Collage.eval_unzip, Collage.total_inf, comap_inf]
  eval_exterior _ _ _ := h.eval_exterior
  eval_image := h.eval_image
  eval_preimage := h.eval_preimage
  eval_amp := h.eval_amp
  eval_rename e _ T := h.eval_rename e T
  eval_peel e _ Z T := h.eval_peel e Z T

end Islands.Good

/-- Slot collage construction. -/
theorem hasCollages : HasCollages where
  exists_collage {_} _ _ {_} {_} {_} _ {A} h := ⟨A.canvas, h.canvas_natural⟩

end OAI.NumberTheory.BSD.RADCOM.C10
