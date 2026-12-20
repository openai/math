module
public import OAI.NumberTheory.BSD.RADCOM.Cat.ProjectorDefs
public import OAI.NumberTheory.BSD.RADCOM.Cat.Maps.PP
public import OAI.NumberTheory.BSD.RADCOM.Cat.Length
import OAI.NumberTheory.BSD.RADCOM.Cat.Projector
import OAI.NumberTheory.BSD.RADCOM.Cat.Length.Basic

/-!
# Grading cuts across short exact sequences
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
open Sheet Ob Arr Cut

/-- A typed short exact sequence. -/
structure Row (C : Sheet) where
  L : C.Ob
  M : C.Ob
  R : C.Ob
  i : C.Arr
  p : C.Arr
  ion : i :ₒ L ⟶ M
  pon : p :ₒ M ⟶ R
  seq : ShortExact i p

namespace Row

variable {C : Sheet}

/-- Vertical maps of two rows. -/
structure Vert (r s : Row C) (a b c : C.Arr) : Prop where
  lon : a :ₒ r.L ⟶ s.L
  mon : b :ₒ r.M ⟶ s.M
  ron : c :ₒ r.R ⟶ s.R
  left : s.i ⊚ a = b ⊚ r.i
  right : s.p ⊚ b = c ⊚ r.p

/-- A grading cut. -/
structure Gr (r : Row C) (X Y Z : C.Cut) : Prop where
  le : Y ≤ r.M.full
  left : r.i.comap Y = X
  right : r.p.map Y = Z

variable (r : Row C)

@[wt] theorem isrc : r.i.src = r.L := r.ion.src
@[wt] theorem itgt : r.i.tgt = r.M := r.ion.tgt
@[wt] theorem psrc : r.p.src = r.M := r.pon.src
@[wt] theorem ptgt : r.p.tgt = r.R := r.pon.tgt

variable {r} {s t : Row C} {a b c a' b' c' : C.Arr}
  {X Y Z X' Y' Z' : C.Cut}

@[wt] theorem vert_iff : r.Vert s a b c ↔
    (a :ₒ r.L ⟶ s.L) ∧ (b :ₒ r.M ⟶ s.M) ∧ (c :ₒ r.R ⟶ s.R) ∧
    s.i ⊚ a = b ⊚ r.i ∧ s.p ⊚ b = c ⊚ r.p :=
  ⟨fun ⟨h,k,l,m,n⟩ ↦ ⟨h,k,l,m,n⟩, fun ⟨h,k,l,m,n⟩ ↦ ⟨h,k,l,m,n⟩⟩

theorem Gr.lle (h : r.Gr X Y Z) : X ≤ r.L.full := by
  rw [← h.left]
  wt

theorem Gr.rle (h : r.Gr X Y Z) : Z ≤ r.R.full := by
  rw [← h.right]
  wt

theorem Gr.map_i (h : r.Gr X Y Z) : r.i.map X ≤ Y :=
  (map_le_iff_le_comap (r.isrc.symm ▸ h.lle)).mpr h.left.ge

theorem Gr.mono (h : r.Gr X Y Z) (k : r.Gr X' Y' Z') (l : Y ≤ Y') :
    X ≤ X' ∧ Z ≤ Z' := by
  rw [← h.left, ← h.right, ← k.left, ← k.right]
  exact ⟨comap_mono _ l, map_mono _ l⟩

theorem Vert.map_le (v : r.Vert s a b c)
    (h : r.Gr X Y Z) (k : s.Gr X' Y' Z')
    (l : b.map Y ≤ Y') :
    a.map X ≤ X' ∧ c.map Z ≤ Z' := by
  constructor
  · rwₒ [← k.left, ← map_le_iff_le_comap, ← map_comp, v.left, map_comp]
    exact (map_mono _ h.map_i).trans l
  · rw [← h.right, ← map_comp, ← v.right, map_comp, ← k.right]
    exact map_mono _ l

theorem Vert.comp (v : s.Vert t a b c) (w : r.Vert s a' b' c') :
    r.Vert t (a ⊚ a') (b ⊚ b') (c ⊚ c') :=
  ⟨by wt, by wt, by wt,
    by rw [← comp_assoc, v.left, comp_assoc, w.left, ← comp_assoc],
    by rw [← comp_assoc, v.right, comp_assoc, w.right, ← comp_assoc]⟩

theorem Vert.uniq (v : r.Vert s a b c) (w : r.Vert s a' b' c') (h : b = b') :
    a = a' ∧ c = c' :=
  ⟨s.seq.mono.cancel (by wt) (by wt) (by rw [v.left, w.left, h]),
    r.seq.epi.cancel (by wt) (by wt) (by rw [← v.right, ← w.right, h])⟩

theorem Vert.ker (v : r.Vert s a b c) :
    r.i.comap b.ker = a.ker := by
  rwₒ [← ker_comp, ← v.left, s.seq.mono.ker_comp]

theorem Vert.im (v : r.Vert s a b c) :
    s.p.map b.im = c.im := by
  rwₒ [← im_comp, v.right, r.seq.epi.im_comp]

theorem Vert.im_le (v : r.Vert s a b c) :
    a.im ≤ s.i.comap b.im := by
  rwₒ [← map_le_iff_le_comap, ← im_comp, v.left]
  rw [im_comp]
  exact map_le_im _ _

theorem Vert.rest (v : r.Vert r a b c) :
    r.Vert r a.rest b.rest c.rest := by
  refine ⟨by wt, by wt, by wt, ?_, ?_⟩
  · change r.i ⊚ (a.src.id + -a) = (b.src.id + -b) ⊚ _
    rwₒ [comp_add, add_comp, comp_id, id_comp, comp_neg, neg_comp, v.left]
  · change r.p ⊚ (b.src.id + -b) = (c.src.id + -c) ⊚ _
    rwₒ [comp_add, add_comp, comp_id, id_comp, comp_neg, neg_comp, v.right]

theorem Vert.proj (v : r.Vert r a b c) (h : b.Proj r.M) :
    a.Proj r.L ∧ c.Proj r.R := by
  have e := (v.comp v).uniq v h.idem
  exact ⟨⟨v.lon, e.1⟩, ⟨v.ron, e.2⟩⟩

theorem Vert.gr_im (v : r.Vert r a b c) (h : b.Proj r.M) :
    r.Gr a.im b.im c.im := by
  refine ⟨by wt, ?_, v.im⟩
  rw [← h.ker_rest, v.rest.ker, (v.proj h).1.ker_rest]

theorem Vert.gr_ker (v : r.Vert r a b c) (h : b.Proj r.M) :
    r.Gr a.ker b.ker c.ker := by
  refine ⟨by wt, v.ker, ?_⟩
  rw [← h.im_rest, v.rest.im, (v.proj h).2.im_rest]

theorem Gr.uniq (h : r.Gr X Y Z) (k : r.Gr X' Y' Z') (e : Y = Y') :
    X = X' ∧ Z = Z' := by
  rw [← h.left, ← h.right, e]
  exact ⟨k.left, k.right⟩

variable {D : Sheet} (F : C.Map D) [F.Total] [F.ExactOn]

/-- Image row along a total exact additive functor. -/
def map (r : Row C) : Row D where
  L := F.ob r.L
  M := F.ob r.M
  R := F.ob r.R
  i := F.arr r.i
  p := F.arr r.p
  ion := by wt
  pon := by wt
  seq := F.shortExact_arr r.seq (by wt) (by wt) (by wt)

theorem Vert.map (v : r.Vert s a b c) :
    (r.map F).Vert (s.map F) (F.arr a) (F.arr b) (F.arr c) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> dsimp only [Row.map]
  · wt
  · wt
  · wt
  · rwₒ [← F.arr_comp, v.left, F.arr_comp]
  · rwₒ [← F.arr_comp, v.right, F.arr_comp]

/-- Disjointness of grading cut and vertical image restricts to the left. -/
theorem Vert.inf_left (v : r.Vert s a b c) (g : s.Gr X Y Z)
    (h : Y ⊓ b.im = ⊥) :
    X ⊓ a.im = ⊥ := by
  apply bot_unique
  refine (inf_le_inf g.left.ge v.im_le).trans ?_
  rw [← comap_inf, h, comap_bot, s.seq.mono.ker]

/-- And if spanning left, disjointness descends to the right. -/
theorem Vert.inf_right (v : r.Vert s a b c) (g : s.Gr X Y Z)
    (h : Y ⊓ b.im = ⊥) (span : X ⊔ a.im = s.L.full) :
    Z ⊓ c.im = ⊥ := by
  have ker : s.p.ker ≤ Y ⊔ (s.p.ker ⊓ b.im) := by
    rw [← s.seq.eq]
    have e : s.i.im = s.i.map X ⊔ s.i.map a.im := by
      rw [← map_sup, span, ← s.isrc]
      rfl
    nth_rw 1 [e]
    exact sup_le_sup g.map_i (le_inf (map_le_im ..)
      ((map_le_iff_le_comap (by wt)).mpr v.im_le))
  rw [← g.right, ← v.im, inf_comm, ← map_inf_comap]
  apply bot_unique
  rwₒ [map_le_iff_le_comap, comap_bot, comap_map]
  refine (inf_le_inf le_rfl (sup_le ker (show Y ⊓ _ ≤ _ from
    inf_le_left.trans le_sup_left))).trans ?_
  rw [← inf_sup_assoc_of_le _ inf_le_right, inf_comm _ Y, h, bot_sup_eq]
  exact inf_le_left

theorem Gr.add (g : r.Gr X Y Z) (q : C.Charge) :
    q X + q Z = q Y := by
  rw [← g.left, ← g.right, q.comap_mono_arr r.seq.mono, r.seq.eq, add_comm, inf_comm]
  exact q.map _ (r.psrc.symm ▸ g.le)

theorem add_full (r : Row C) (q : C.Charge) :
    q r.L.full + q r.R.full = q r.M.full := by
  rw [← r.isrc, ← r.ptgt, ← r.itgt]
  exact (q.shortExact r.seq).symm

/-- Disjointness in the outer terms when the predicted left lengths are complementary. -/
theorem Vert.inf (v : r.Vert s a b c) (g : s.Gr X Y Z)
    (h : Y ⊓ b.im = ⊥)
    (q : C.Charge) (strict : StrictMonoOn q (Set.Iic s.L.full))
    (len : q X + q a.im = q s.L.full) :
    X ⊓ a.im = ⊥ ∧ Z ⊓ c.im = ⊥ := by
  have left := v.inf_left g h
  refine ⟨left, v.inf_right g h ?_⟩
  have le : X ⊔ a.im ≤ s.L.full := sup_le g.lle (by wt)
  by_contra ne
  exact (strict le Set.self_mem_Iic (le.lt_of_ne ne)).ne
    ((q.sup (disjoint_iff.mpr left)).trans len)

end Row
end OAI.NumberTheory.BSD.RADCOM.C06.Transfer.Grading
