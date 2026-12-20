module

public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Iris
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.CapDrop
public import OAI.NumberTheory.BSD.RADCOM.C09.Volume.Cells

/-!
# Projecting a layer and projecting an outer block
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.BSD.RADCOM.C09


open Weaver Sheet Filter Topology OAI.NumberTheory.HeckeWeil.AR
open scoped Classical

variable {W : Coh} [W.Core] {G : QGroup} {a : ℕ}
variable {L : Weaver W G} {R : Rotor W G} {S : Sky G a}
variable {ι J K : Type} [Finite ι] [Finite J] [Finite K]
variable {f : J ↪ ι} {g : K ↪ ι} {E : Edges ι (Profile G)} {q : ι → Profile G}

section
namespace Weaver.Link

variable [W.Scaled] [R.Law] [R.HasTapes] [S.Basic] [C08.StarTheory.{0}]
  [TensorPressureTheory]

section

variable [C08.RectangleTheory]

lemma project_iris (h : L.Link R S) (hE : E.Lsc) (hq : ∀ i, (q i).Lsc)
    {p F : ι → Profile G} (hp : ∀ i, (p i).Lsc) (hf : ∀ i, ((q + F) i).Lsc)
    {P Q} (hP : S.regular P) (hQ : S.regular Q) (l : P ≤ Q)
    (rect : ∀ i, (p i).Rect (F i) (Q - P)) (w u t) :
    S.iris (E.aug p) (vaug q P) (vaug w u) t - S.iris (E.aug p) (vaug q Q) (vaug w u) t ≤
      ∫ x, S.iris E (q + F) w (t+x) ∂S.layer u P Q := by
  have := h.ready
  let b : L.Cloth (ι ⊕ Unit) := ⟨palette _, vaug w u⟩
  let c := b.pull (bud ι)
  let j := rootSlot ι
  let T := b.slot j
  let z (M) := b.fieldCut (E.aug p) (vaug q M)
  have rP : W.Reg T.obj (T.ker P) := h.reg _ _ hP
  have rQ : W.Reg T.obj (T.ker Q) := h.reg _ _ hQ
  have qle : T.ker Q ≤ T.ker P := (b.basic j).ker_anti l
  have eq (M) : z M = b.sec (E.aug p) ⊓ T.ker M * c.kernels q := by
    unfold z Cloth.fieldCut
    rw [b.kernels_peel (removesRoot ι), comp_bud_vaug, vaug_root]
  have ker : z P ⊓ T.ker Q * c.full = z Q := by
    rw [eq, eq, inf_assoc, Cut.mul_inf_mul_cut rP.le rQ.le (c.kernels_le q)
      (le_refl c.full),
      inf_eq_right.mpr qle, inf_eq_left.mpr (c.kernels_le q)]
  have small : z P ≤ T.ker P * c.kernels q := by rw [eq]; exact inf_le_right
  have proj : z P ≤ (b.fiber j).cross c.baseOb (T.ker Q) (c.fieldCut E (q+F)) := by
    rw [show T.ker Q = T.ker (P + (Q-P)) by rw [add_tsub_cancel_of_le l]]
    exact b.sec_increment (E := E.aug p) (F := Q-P) (H := F) (Y := z P)
      R.rectangle_spec h.toNormal (removesRoot ι)
      (fun i => (rect i).rev) P q (b.field_le_sec (E.aug p) _) small
  have el (M) (hM : S.regular M) (i) : (vaug q M i).Lsc := by
    cases i with
    | inl i => exact hq i
    | inr _ => exact Sky.Basic.regular_lsc hM
  unfold z at ker
  rw [show vaug w u = b.width from rfl, ← b.cap_field h (hE.aug hp) (el P hP),
    ← b.cap_field h (hE.aug hp) (el Q hQ), b.obj_peel (removesRoot ι),
    ← ker, h.layer (b.color j) u hP hQ l, show w = c.width from rfl]
  simp_rw [← c.cap_field h hE hf]
  exact rQ.out_layer rP qle ⟨c.neutral.bundle, c.field_le ..⟩
    (small.trans (mul_le_mul' le_rfl (c.kernels_le q))) proj _

lemma project (h : L.Link R S) (i : ι)
      (E F : Edges ι (Profile G))
      (hE : E.All S.regular) (_hF : F.Lsc) (hEF : (E + F).All S.regular)
      (hoff : F.erase i = 0)
      (p p' : ι → Profile G) (hp : ∀ j, S.regular (p j)) (hp' : S.regular (p' i))
      (hsame : ∀ j, j ≠ i → p' j = p j)
      (hle : p i ≤ p' i)
      (hrect : ∀ j, j ≠ i → (p j).Rect (F i j) (p' i - p i))
      (w) {u : ℝ} (_hW : (p' i).mass < u) :
    S.raw (E.aug p) (vaug w u) - S.raw (E.aug p') (vaug w u) ≤
      ∫ x, S.raw (E + F) (w + atOne i x) ∂S.layer u (p i) (p' i) := by
  have ep : verase p' i = verase p i := funext fun j => hsame j.1 j.2
  have el := S.lsc_of_regular hE
  have fl := S.lsc_of_regular hEF
  have pl (j) : (p j).Lsc := Sky.Basic.regular_lsc (hp j)
  have pl' (j) : (p' j).Lsc := by
    by_cases e : j = i
    · subst j; exact Sky.Basic.regular_lsc hp'
    · rw [hsame j e]; exact pl j
  rw [S.raw_aug_as_iris el pl _ _ i, S.raw_aug_as_iris el pl' _ _ i, ep]
  simp_rw [S.raw_as_iris_add fl, Edges.erase_add, hoff, add_zero]
  exact h.project_iris (el.erase i) (q := E.out i) (p := verase p i) (F := F.out i)
    (fun _ => el _ _) (fun _ => pl _) (fun _ => fl _ _) (hp i) hp' hle
    (fun j => hrect _ j.2) _ _ _

end

end Weaver.Link
end

namespace Weaver.Cloth
variable [L.Ready] (b : L.Cloth (ι ⊕ J))

lemma sec_block_add (E : Edges (ι ⊕ J) (Profile G)) (F : Edges ι (Profile G)) :
    let E' := E + F.block 0 0
    b.sec E' = b.sec E ⊓
      (b.pull (embedLeft ι J)).sec (E'.submatrix (embedLeft ι J)) *
        (b.pull (embedRight ι J)).full := by
  intro E'
  refine le_antisymm (le_inf (b.sec_anti ?_) (b.sec_le_block (dividesSum ..) E')) ?_
  · intro i j
    exact le_add_of_nonneg_right zero_le
  apply b.le_sec.mpr
  refine ⟨inf_le_left.trans (b.sec_le E), ?_⟩
  rintro (i|i) (j|j) h
  · exact inf_le_right.trans
      (((b.le_sec_block (dividesSum ..) E').mp le_rfl).2 i j
        (fun e => h (congrArg Sum.inl e)))
  all_goals
    simp only [E', Edges.add_apply, Edges.block_inl_inr, Edges.block_inr_inl,
      Edges.block_inr_inr, Pi.zero_apply, Edges.zero_apply, star_zero, add_zero]
    exact inf_le_left.trans (b.sec_le_edge E h)

lemma field_shades_block_add [L.Shaded] (E : Edges (ι ⊕ J) (Profile G))
    (F : Edges ι (Profile G)) (q) (p : ι → Profile G) :
    let c := b.pull (embedLeft ι J)
    let d := b.pull (embedRight ι J)
    let E' := E + F.block 0 0
    b.fieldCut E' q ⊓ b.shades (Sum.elim p 0) =
      b.fieldCut E q ⊓ (c.sec (E'.submatrix (embedLeft ι J)) ⊓ c.shades p) * d.full := by
  intro c d E'
  have sh : b.shades (Sum.elim p 0) = c.shades p * d.full := by
    rw [b.shades_split (dividesSum ..)]
    change c.shades p * d.shades 0 = _
    rw [d.shades_zero]
  rw [fieldCut, fieldCut, b.sec_block_add E F, sh,
    Cut.inf_mul_cut (c.sec_le _) (c.shades_le _) (le_refl d.full)]
  rw [inf_right_comm (b.sec E) _ (b.kernels q), inf_assoc]

end Weaver.Cloth


variable [W.Scaled] [R.Law] [R.HasTapes] [S.Basic] [C08.StarTheory.{0}]
  [TensorPressureTheory]

lemma Weaver.Link.internalRaw (h : L.Link R S) : S.InternalRaw := by
  have := h.ready
  have := h.shaded
  intro ι J _ _ E F q hE hF hq w u hu s t _ l E' w'
  choose p hp using fun i => Cells.exists_mass G (hu i)
  let f := embedLeft ι J
  let g := embedRight ι J
  have div : Divides f g := dividesSum ..
  let b : L.Cloth (ι ⊕ J) := ⟨palette _, w⟩
  let c := b.pull f
  let d := b.pull g
  have he' : E'.Lsc := hE.add (hF.block (by simp) (by simp))
  have ql (i) := Sky.Basic.regular_lsc (hq i)
  have w'e : w' = fun i => b.width i - (Sum.elim p 0 i).mass := by
    funext i; cases i <;> simp [w', b, hp]
  rw [w'e, ← b.cap_field_shades h he' ql, ← b.len_field_shades h he',
    show w = b.width from rfl, ← b.cap_field h hE ql, ← b.len_field h hE,
    b.field_shades_block_add E F, b.obj_split div]
  have k := (c.clear_sec (E'.submatrix f)).inf (c.clear_shades p)
  have sm : b.fieldCut E q ≤ c.full * d.fieldCut (E.submatrix g) (q ∘ g) :=
    (b.field_le_split div E q).trans (mul_le_mul' (c.field_le ..) le_rfl)
  refine (k.out_compare ⟨d.neutral.bundle, d.field_le ..⟩ sm l).trans ?_
  rw [add_comm]
  refine add_le_add (le_refl _) ?_
  change _ ≤ budget c.width * S.iris (E.submatrix g) (q ∘ g) d.width s
  have eg : (E.submatrix g).Lsc := fun _ _ => hE _ _
  rw [← d.cap_field (q := q ∘ g) h eg (fun i => ql (g i))]
  exact mul_le_mul_of_nonneg_right (by
    let := Fintype.ofFinite ι; rw [c.r_obj_univ]; exact le_budget _) (d.neutral.bundle.cap_nonneg ..)

end OAI.NumberTheory.BSD.RADCOM.C09
