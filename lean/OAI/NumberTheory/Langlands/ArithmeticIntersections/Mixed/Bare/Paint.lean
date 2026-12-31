module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed.Bare.CellPad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Beta.Wings.Insign.InsignOps
import OAI.NumberTheory.Langlands.GenericCylinder

/-!
# Comparisons on bare data: padded signs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed

namespace Bare

open CategoryTheory.Langlands Geometry.Langlands

open scoped Ac
open Beta BLine LForm

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K]
  [GenericKit.{0}] {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]
  [Subsingleton (Eval C)] [LMS.CompletionTheory.{0}]
  {Ω : Type} {b : Box K}
  {W : Wings b (FB.system C)} {s : Stage b Ω}
  {P Q R : FG C} {A : LForm P} {B : LForm Q} {D : LForm R}
  {x : Ω → Cell A} {y : Ω → Cell B} {σ τ : Rack.Side}

lemma move_base (h : W.Insign s σ x)
    {L : LForm P} {z : Ω → Cell L} (e : ∀ i, (x i).val = (z i).val) :
    W.Insign s σ z := by
  have t : EBT.Same (Finish.mk A) (Finish.mk L) :=
    (x s.o).same.symm.trans (by rw [e]; exact (z s.o).same)
  have k : (fun i => EBT.Cell.rebase t (x i)) = z :=
    funext fun i => EBT.Cell.ext (e i)
  exact k ▸ h.rebase t

lemma move (h : W.Insign s σ x) (e : IsoA P Q)
    (he : ∀ i, CForm.reframe e (x i).val = (y i).val) :
    W.Insign s σ y :=
  move_base (h.reframe e) he

/-- Signed after padding by the origin in a rank-one cell. -/
def Paint (W : Wings b (FB.system C)) (s : Stage b Ω) (σ : Rack.Side) (x : Ω → Cell A) : Prop :=
  ∃ (R : FG C) (D : LForm R), len (FG C) R = 1 ∧
    W.Insign s σ (fun i => Cell.tensor (x i) (0 : Cell D))

lemma Pads.paint (h : Pads x y) (k : W.Insign s σ y) : Paint W s σ x := by
  obtain ⟨_,D,e,n,_,t⟩ := h
  refine ⟨_,D,n,move k e.symm fun i => ?_⟩
  rw [← t, CForm.reframe_symm]

lemma paint (h : W.Insign s σ x) : Paint W s σ x :=
  ⟨_, LForm.base (tUnit (FB C)), FG.len_unit, h.tensor (.const _)⟩

namespace Paint

lemma move (h : Paint W s σ x) (e : IsoA P Q)
    (he : ∀ i, CForm.reframe e (x i).val = (y i).val) :
    Paint W s σ y := by
  obtain ⟨_,L,n,g⟩ := h
  refine ⟨_,L,n,Bare.move g (e.tensor (.refl _)) fun i => ?_⟩
  rw [Cell.val_tensor, Cell.val_tensor, ← CForm.tensor_reframe, he, CForm.reframe_refl]

lemma braid (h : Paint W s σ (fun i => Cell.tensor (x i) (y i))) :
    Paint W s σ (fun i => Cell.tensor (y i) (x i)) :=
  h.move (tBraid ..) fun _ => CForm.tensor_braid ..

lemma left {z : Ω → Cell D}
    (h : Paint W s σ (fun i => Cell.tensor (x i) (Cell.tensor (y i) (z i)))) :
    Paint W s σ (fun i => Cell.tensor (Cell.tensor (x i) (y i)) (z i)) :=
  h.move (tAssoc ..).symm fun i => by
    simp only [Cell.val_tensor, ← CForm.tensor_assoc, CForm.reframe_symm]

lemma assoc {z : Ω → Cell D}
    (h : W.Insign s σ (fun i => Cell.tensor (Cell.tensor (x i) (y i)) (z i))) :
    W.Insign s σ (fun i => Cell.tensor (x i) (Cell.tensor (y i) (z i))) :=
  Bare.move h (tAssoc ..) fun _ => CForm.tensor_assoc ..

lemma remove (h : Paint W s σ (fun i => Cell.tensor (x i) (0 : Cell B)))
    (m : len (FG C) Q = 1) : Paint W s σ x := by
  obtain ⟨_,L,n,g⟩ := h
  exact ⟨_, B.tensor L, by rw [len_tObj, m, n, one_mul],
    by simpa only [Cell.tensor_zero] using assoc g⟩

lemma prepend (h : Paint W s σ y) (g : W.Insign s σ x) :
    Paint W s σ (fun i => Cell.tensor (x i) (y i)) := by
  obtain ⟨_,L,n,h⟩ := h
  exact (paint (g.tensor h)).left.remove n

lemma tensor (h : Paint W s σ x) (k : Paint W s σ y) :
    Paint W s σ (fun i => Cell.tensor (x i) (y i)) := by
  obtain ⟨_,L,n,k⟩ := k
  exact (h.prepend k).braid.left.remove n

lemma more (h : W.Insign s σ (fun i => Cell.tensor (x i) (0 : Cell B))) (D : LForm R) :
    W.Insign s σ (fun i => Cell.tensor (x i) (0 : Cell (B.tensor D))) := by
  simpa only [Cell.tensor_zero] using assoc (h.tensor (.const (0 : Cell D)))

lemma together (h : Paint W s σ x) (k : Paint W s τ y) :
    ∃ (R : FG C) (D : LForm R), len (FG C) R = 1 ∧
      W.Insign s σ (fun i => Cell.tensor (x i) (0 : Cell D)) ∧
      W.Insign s τ (fun i => Cell.tensor (y i) (0 : Cell D)) := by
  obtain ⟨_,L,m,h⟩ := h
  obtain ⟨_,M,n,k⟩ := k
  refine ⟨_, L.tensor M, by rw [len_tObj, m, n, one_mul], more h M,
    Bare.move (more k L) ((IsoA.refl _).tensor (tBraid ..)) fun i => ?_⟩
  rw [Cell.val_tensor, Cell.val_tensor, ← CForm.tensor_reframe, CForm.reframe_refl,
    ← Cell.tensor_zero, ← Cell.tensor_zero (L := L) (M := M),
    Cell.val_tensor, Cell.val_tensor, CForm.tensor_braid]

lemma sum (h : Paint W s σ x) (k : Paint W s σ y) :
    Paint W s σ (fun i => Cell.sum (x i) (y i)) := by
  obtain ⟨_,L,n,g,k⟩ := h.together k
  exact ⟨_,L,n,Bare.move (g.sum k) _ (fun _ => CForm.reframe_sum_tensor ..)⟩

lemma project (h : Paint W s .pos x) {f : Mor P Q} (hf : f.Epic) :
    Paint W s .pos (fun i => Cell.project hf (x i)) := by
  obtain ⟨R,L,n,g⟩ := h
  exact ⟨_,L,n,move_base (g.project ((tRight_exact R).map_epic hf))
    (fun _ => (CForm.project_tensor ..).symm)⟩

lemma restrict (h : Paint W s .neg x) {f : Mor Q P} (hf : f.Monic) :
    Paint W s .neg (fun i => Cell.restrict hf (x i)) := by
  obtain ⟨R,L,n,g⟩ := h
  exact ⟨_,L,n,move_base (g.restrict ((tRight_exact R).map_monic hf))
    (fun _ => (CForm.restrict_tensor ..).symm)⟩

variable [IsAlgClosed K]

lemma shift (h : Paint W s σ x) {f} (hf : W.Prescription s f) :
    Paint W s σ (fun i => BT.shift (x i) (f i)) := by
  obtain ⟨_,L,n,g⟩ := h
  exact ⟨_,L,n,move_base (g.shift hf) (fun _ => CForm.eshift_tensor_left ..)⟩

variable [CompleteSpace K] [Rack.NatTransferWorks.{0,0}]

lemma rank (h : Paint W s .pos x) : W.Comparison s (fun i => rk (x i)) := by
  obtain ⟨_,_,n,g⟩ := h
  simpa only [rk_pad n] using g.rank

lemma neg_rank (h : Paint W s .neg x) : W.Comparison s (fun i => -rk (x i)) := by
  obtain ⟨_,_,n,g⟩ := h
  simpa only [rk_pad n] using g.neg_rank

lemma gap (h : Paint W s .pos x) {z} (k : Paint W s .neg z) :
    W.Comparison s (fun i => Langlands.gap (x i) (z i)) := by
  obtain ⟨_,_,n,g,k⟩ := h.together k
  simpa only [gap_pad n] using g.gap k

end Paint

end Bare

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Mixed
