module

public import OAI.NumberTheory.Langlands.AR.Tariff.TariffValue
import OAI.NumberTheory.Langlands.Win.WinLaw
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Boxes for floors in a fixed window

Quotient rows by everything read up to the floor. The resulting reading
map descends to windows starting at the floor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.AR.Tariff.Depot

open scoped Ac
open Boxes

section

variable {C : Ac} [Abel C] {X Y Z : C}

open Classical in
def descend (f : Mor X Y) (g : Mor X Z) : Mor Y Z :=
  if h : f.Epic ∧ f.ker ≤ g.ker then h.1.desc g h.2 else 0

theorem seq_descend {f : Mor X Y} {g : Mor X Z} (hf : f.Epic) (h : f.ker ≤ g.ker) :
    f ≫ₐ descend f g = g := by
  rw [descend, dite_eq_left ⟨hf, h⟩, Mor.Epic.seq_desc]

end

variable {I V : Type} {n : I → ℝ} {p : Tariff n V} {a b : V → ℝ} [Fintype V]

section Maps

variable {R : AR n} (M : p.Depot R) {X Y : R.C}

def slide (v : V) X (a : V → ℝ) :=
  (M.base v).map (p.drop R v X (a v))

def rug (X) (a : V → ℝ) : Sb (M.showRow X) :=
  Finset.univ.sup fun v => ((M.read v).app X).push (M.slide v X a).ker

theorem rug_ge (v) (X) (a : V → ℝ) :
    ((M.read v).app X).push (M.slide v X a).ker ≤ M.rug X a :=
  by unfold rug; apply Finset.le_sup (Finset.mem_univ v)

def fromFloor (v : V) X (a : V → ℝ) :=
  descend (M.slide v X a) ((M.read v).app X ≫ₐ (M.rug X a).proj)

@[instance_reducible]
def boxes : Boxes p.e R where
  C := M.C
  base := M.base
  box X a := (M.rug X a).quot
  read v X a l t := (M.base v).map ((R.win (p.e v) X).ch l t (a v) p.T) ≫ₐ M.fromFloor v X a
  shrink {X Y} f a b := descend (M.rug X a).proj (M.showRow.map f ≫ₐ (M.rug Y b).proj)

theorem boxes_ch v X {l t l' t'} (hl : l ≤ l') (ht : t ≤ t') (hla : l' ≤ a v) (ht' : t' ≤ p.T) :
    (M.base v).map ((R.win (p.e v) X).ch l t l' t') ≫ₐ M.boxes.read v X a l' t' =
      M.boxes.read v X a l t := by
  simp only [boxes]
  rw [← Mor.seq_assoc, ← AF.map_seq, Ac.Obj.ch_trans _ hl ht hla ht']

variable {M} (h : ∀ v, (M.base v).Exact)
include h

omit [Fintype V] in
theorem slide_epi v X (ha : p.low ≤ a) : (M.slide v X a).Epic :=
  (h v).map_epic ((R.win_law _ X).toExact.epic (ha v) _)

theorem fromFloor_eq v X (ha : p.low ≤ a) :
    M.slide v X a ≫ₐ M.fromFloor v X a = (M.read v).app X ≫ₐ (M.rug X a).proj :=
  seq_descend (slide_epi h v X ha) (by
    rw [Mor.ker_seq, Sb.ker_proj]; exact Mor.push_le_iff.mp (M.rug_ge ..))

theorem route v (f : Mor X Y) (ha : p.low ≤ a) (hab : a ≤ b) :
    (M.read v).app X ≫ₐ M.showRow.map f ≫ₐ (M.rug Y b).proj =
      M.slide v X a ≫ₐ (M.base v).map (((R.win (p.e v)).map f).seg (a v) p.T) ≫ₐ
        M.boxes.read v Y b (a v) p.T := by
  rw [← Mor.seq_assoc, ← AT.natural, Mor.seq_assoc, ← fromFloor_eq h v Y (ha.trans hab)]
  change (M.base v).map (((R.win (p.e v)).map f).seg _ _) ≫ₐ _ = _
  simp only [boxes, slide, drop, ← Mor.seq_assoc, ← AF.map_seq]
  rw [Mor.seg_nat _ (ha v) le_rfl, Mor.seq_assoc,
    Ac.Obj.ch_trans _ (ha v) le_rfl (hab v) le_rfl]

theorem shrink_eq (f : Mor X Y) (ha : p.low ≤ a) (hab : a ≤ b) :
    (M.rug X a).proj ≫ₐ M.boxes.shrink f a b = M.showRow.map f ≫ₐ (M.rug Y b).proj := by
  apply seq_descend (M.rug X a).proj_epic
  rw [Sb.ker_proj]
  refine Finset.sup_le fun v _ => ?_
  rw [Mor.push_le_iff, ← Mor.ker_seq, route h v f ha hab]
  exact Mor.ker_le_seq ..

theorem boxes_natural v (f : Mor X Y) (ha : p.low ≤ a) (hab : a ≤ b)
    {l t} (hla : l ≤ a v) (ht : t ≤ p.T) :
    M.boxes.read v X a l t ≫ₐ M.boxes.shrink f a b =
      (M.base v).map (((R.win (p.e v)).map f).seg l t) ≫ₐ M.boxes.read v Y b l t := by
  have mid : M.fromFloor v X a ≫ₐ M.boxes.shrink f a b =
      (M.base v).map (((R.win (p.e v)).map f).seg (a v) p.T) ≫ₐ M.boxes.read v Y b (a v) p.T := by
    apply (slide_epi h v X ha).cancel.mp
    rw [← Mor.seq_assoc, fromFloor_eq h _ _ ha, Mor.seq_assoc,
      shrink_eq h f ha hab, route h v f ha hab]
  change ((M.base v).map _ ≫ₐ _) ≫ₐ _ = _
  rw [Mor.seq_assoc, mid, ← Mor.seq_assoc, ← AF.map_seq, Mor.seg_nat _ hla ht,
    AF.map_seq, Mor.seq_assoc, M.boxes_ch v Y hla ht (hab v) le_rfl]

variable {t : V → ℝ}

theorem rug_le (D : Stack p.e R X a t) : M.rug X a ≤ M.span (p.back D) := by
  refine Finset.sup_mono_fun (fun v _ => Mor.push_mono _ ?_)
  rw [slide, ← (h v).sub_ker, back]
  exact AF.sub_mono _ (Mor.ker_le_pull ..)

theorem rug_eq (X) (a) :
    M.rug X a = M.span (p.back (⊤ : Stack p.e R X a a)) := by
  refine Finset.sup_congr rfl (fun v _ => congrArg _ ?_)
  rw [slide, ← (h v).sub_ker, back]
  have z := (R.win_law (p.e v) X).toExact.isZero (le_refl (a v))
  rw [z.eq_from ((R.win (p.e v) X).ch _ _ _ _), Mor.zero_push, Mor.pull_bot]

theorem box_rk (D : Stack p.e R X a t) (ha : p.low ≤ a) :
    rk (M.boxes.span D) + rk (M.rug X a) = rk (M.span (p.back D)) := by
  have key : (M.rug X a).proj.push (M.span (p.back D)) = M.boxes.span D := by
    rw [span, push_sup]
    refine Finset.sup_congr rfl (fun v _ => ?_)
    rw [← Mor.seq_push, ← fromFloor_eq h v X ha, Mor.seq_push, back, (h v).sub_pull]
    rw [← slide, (slide_epi h v X ha).push_pull, (h v).sub_push, ← Mor.seq_push]; rfl
  have add := (len _).sb_push_add (M.rug X a).proj (M.span (p.back D))
  rw [key, Sb.ker_proj, inf_eq_right.mpr (rug_le h D)] at add
  exact add

end Maps

variable {Ω : Type} {Z : Ladder n Ω} {L : Panel.Law Ω} (h : Z.Good L)
    {i : ℕ} {M : p.Depot (Z.R i)} (hm : p.Realizes Z i M)
include h hm

theorem len_showRow X :
    len M.C (M.showRow X) = p.fee * len _ ((Z.R i).gen X) := by
  rw [← Sb.rk_top, ← hm.span_top, ← EReal.coe_eq_coe_iff, hm.value, value_top p h]

theorem rk_rug X (ha : p.Inside a) :
    rk (M.rug X a) = (p.fee - max (Boxes.degree n p.e a) 0) * len _ ((Z.R i).gen X) := by
  rw [rug_eq (fun v => (hm.scales v).exact), ← EReal.coe_eq_coe_iff, hm.value,
    p.value_end h i ha.1 le_rfl ha.2]

theorem boxes_len X (ha : p.Inside a) :
    len _ (M.boxes.box X a) = max (Boxes.degree n p.e a) 0 * len _ ((Z.R i).gen X) := by
  apply add_left_cancel (a := rk (M.rug X a))
  exact ((len _).sb_add_quot _).trans (by rw [len_showRow h hm, rk_rug h hm X ha]; ring)

theorem boxes_span {X t} (D : Stack p.e (Z.R i) X a t) (hd : 0 ≤ Boxes.degree n p.e a)
    (ha : p.Inside a) (hat : a ≤ t) (ht : t ≤ p.high) :
    (rk (M.boxes.span D) : EReal) = price Z i D := by
  rw [← EReal.add_sub_cancel_right (a := (rk _ : EReal)) (b := rk (M.rug X a)),
    ← EReal.coe_add, box_rk (fun v => (hm.scales v).exact) D ha.1,
    hm.value, p.value_back h i D ha.1 hat ht,
    rk_rug h hm X ha, max_eq_left hd, EReal.add_sub_cancel_right]

end OAI.NumberTheory.Langlands.AR.Tariff.Depot
